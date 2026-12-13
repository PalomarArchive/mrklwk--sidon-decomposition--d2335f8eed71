# Local verification record

The three declarations listed in [comparator.json](comparator.json) were checked against the statements in [Challenge.lean](Challenge.lean). The local check used Lean 4.35.0-rc2 and Mathlib commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

## Compilation and axiom check

```sh
lake build Challenge Solution
lake env lean Audit.lean
```

The build succeeded. The only placeholder warnings came from the three statement stubs in the Challenge. The audit, which imports only the Solution, reported

```text
'Sidon.sidon_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sidon.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sidon.partition' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Comparison and independent checking

The toolchain's `leanexport` generated separate closed exports from the two compiled modules. The targets included the three theorems, the permitted axioms, quotient declarations and Lake Comparator's primitive constants. Lake Comparator accepted the comparison, checked the axiom policy, and reported that the default Lean kernel accepted the Solution. The same Solution export passed `con-ron --verified --jobs=4` with 29,536 declarations accepted, including dependencies.

These are local tests on macOS. The comparison used prebuilt exports with Lake's Linux sandbox disabled. It validates those exports and does not establish a trusted build of a remote repository.

The SHA-256 digests below identify the local export files. They are supplied for the record. The archive contains the project sources and the dependency manifest. It omits generated exports and build caches.

| Export | SHA-256 |
| --- | --- |
| Challenge | `44aaa31f2abec2350bb2425fc2bf19ff48c81642e2952708f3b4b01f6e5c0785` |
| Solution | `e7556ccec11e6e15696b10c995c42d8f92c7b8dc3dcf564334fbf1724f36467c` |

On a Linux installation with the sandbox prerequisites for this Lean release, the usual project comparison command is

```sh
lake comparator --config=comparator.json
```

To check the closure of just the three theorems separately with the second kernel, run

```sh
lake env leanexport Solution -- Sidon.sidon_iff Sidon.decomposition Sidon.partition > theorems.ndjson
lake env con-ron --verified --jobs=4 theorems.ndjson
```

The smaller export in the last command omits extra Comparator targets. Its digest and declaration count will differ.
