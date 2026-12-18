"""Source-policy check, plus a coverage check against Lean's module inventory."""
from pathlib import Path
import re
import sys

BANNED = re.compile(r"\b(?:sorry|admit|axiom|axioms|native_decide|implemented_by|unsafe)\b")


def strip(text):
    # Preserve line numbers. Nested block comments include Lean doc comments.
    out = []
    depth = 0
    string = False
    i = 0
    while i < len(text):
        pair = text[i:i+2]
        c = text[i]
        if depth:
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                i += 2
                continue
        elif string:
            if c == "\\":
                i += 2
                continue
            if c == '"':
                string = False
        elif pair == "--":
            i = text.find("\n", i)
            if i == -1:
                break
            continue
        elif pair == "/-":
            depth = 1
            i += 2
            out.append(" ")
            continue
        elif c == '"':
            string = True
        else:
            out.append(c)
            i += 1
            continue
        out.append("\n" if c == "\n" else " ")
        i += 1
    if depth or string:
        raise ValueError("unterminated comment or string")
    return "".join(out)


def main():
    root = Path("Twist.lean")
    sources = [root, *sorted(Path("Twist").rglob("*.lean"))]
    expected = {p.with_suffix("").as_posix().replace("/", ".") for p in sources}
    if len(sys.argv) > 1:
        log = Path(sys.argv[1]).read_text(encoding="utf-8")
        found = set(re.findall(r"^MODULE (.+)$", log, re.M))
        if found != expected or not re.search(r"^CHECKED [1-9]\d* constants$", log, re.M):
            sys.exit(f"incomplete Lean audit, module difference {found ^ expected}")
        print(f"All {len(found)} modules audited.")
        # The inventory includes nested namespaces and structure projections.
        # Auxiliary equations, anonymous proof terms and generated eliminators
        # are already checked by Lean in ci/All.lean.
        inventory = re.findall(r"^CHECK (Twist\.[^\s:]+):", log, re.M)
        generated = {"Twist.Lower.ModeData." + suffix for suffix in
                     ("recOn","mk._flat_ctor","noConfusion","casesOn","noConfusionType","mk","rec")}
        generated.update({"Twist.Gadget.Robust." + suffix for suffix in
                          ("recOn","mk._flat_ctor","noConfusion","casesOn","noConfusionType","mk","rec")})
        generated.update({"Twist.Cert.check." + suffix for suffix in ("match_1","_unsafe_rec","_sunfold")})
        generated.update({"Twist.RootGap.Mixer.draw." + suffix for suffix in ("match_1","_unsafe_rec","_sunfold")})
        public = {name for name in inventory
                  if name not in generated and not re.search(r"\.(?:_proof_\d+|eq_\d+)$", name)}
        names = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(encoding="utf-8"), re.M)
        if not public or len(names) != len(public) or set(names) != public:
            sys.exit(f"explicit audit coverage differs: {set(names) ^ public}")
        print(f"All {len(names)} named public declarations listed once.")
        return
    files = [*sources, Path("Audit.lean"), Path("ci/All.lean")]
    for p in files:
        for n, line in enumerate(strip(p.read_text(encoding="utf-8")).splitlines(), 1):
            # The reporting command is permitted. An axiom declaration is not.
            if m := BANNED.search(re.sub(r"^\s*#print\s+axioms\b", "", line)):
                sys.exit(f"{p}:{n}: forbidden token {m.group()}")
    print(f"Source policy passed for {len(files)} Lean files.")


if __name__ == "__main__":
    main()
