# TLS DNS Name Constraints — Lean 4 Formal Proofs

Machine-checked Lean 4 specification, executable mirror, and equivalence/soundness proofs for X.509 / RFC 5280 DNS Name Constraints (including wildcard certificates, OpenSSL `host_like` hostname rules, and full CA path checking).

## Structure

- **`Constraints/Mirror.lean`** — Direct executable Lean mirror of the Rust DNS name-constraints checker (`dnsWithin`, `wildcardReaches`, `hostLike`, DER subtree parsing, `nameWithinDns`, `pathWithinDnsSubtrees`).
- **`Constraints/Spec.lean`** — Mathematical specifications (`EqIc`, `RawLabel`, `ConcreteLabel`, `HostLikeLabel`, `DnsWithinSpec`, `HostLikeSpec`, `PermittedAllows`, `ExcludedBlocks`, `SubtreesAllow`, `PathAllows`).
- **`Constraints/Proofs.lean`** — Equivalence, soundness, and completeness proofs connecting `Mirror` to `Spec` (75 declarations, including 22 headline audited theorems, 0 `sorry`).
- **`Constraints/Axioms.lean`** — `#print axioms` audit list for the 22 headline theorems (all depend only on Lean's standard `[propext, Classical.choice, Quot.sound]`).
- **`Main.lean`** — Differential-testing oracle executable (`constraints-oracle`) used to cross-check the Lean mirror against Rust on test inputs.

## Browse interactive docs in Edit

Import this repo into Edit, open a terminal, and run:

```sh
wa install lean
lean-doc Constraints.lean --title "TLS DNS Name Constraints" -o index.html
python3 -m http.server 8080
```

Then switch to the **App** view to browse the generated documentation (Overview with the 22 audited theorems, Spec/Mirror/Proofs tabs, hover previews, cross-linked symbols, jump-back history, and collapsible proof folds).

You can also emit a concise Markdown or JSON index directly in the terminal:

```sh
lean-doc Constraints.lean --format md
lean-doc Constraints.lean --format json
```

## Verify locally with `lake`

```sh
lake build
lake env lean Constraints/Axioms.lean
```
