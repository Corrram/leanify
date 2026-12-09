# Brief: new devices (wave 3 of full Mathlib support)

Read /tmp/probe/DEVICE_BRIEF.md, /tmp/probe/CORE_BRIEF.md (all addenda) and /tmp/probe/AGENT_BRIEF.md first; their rules
hold. This brief adds four kinds of device that the ledger does not have yet.

## The rows
/tmp/probe/newdev_rows.tsv (964 blocked Mathlib declarations, 178 with 10 or more uses; columns name, uses, needs, shape,
sig, doc, module; by uses). Each needs, besides what the core reads or says through an existing device, one of:
- class (an element of a quotient is said by a representative): `HasQuotient.Quotient` 268 (`G ⧸ H`, `R ⧸ I`, `M ⧸ N`),
  `Quotient` 55, `ZMod` 67 (an integer modulo `n`), `MeasureTheory.AEEqFun` 55 (a function up to almost everywhere
  equality). An argument `q : R ⧸ I` becomes `x : R` with `q = mk x` (∀ and ∃ over classes are ∀ and ∃ over
  representatives); a map on the quotient is a map on `R` constant on classes (`if h : … then F (lift g h) else …`); a
  result in the quotient is said through `mk` (an equation of classes, or `the class of $x$`).
- synonym (a type that is the same type with other structure): `MulOpposite` 115, `AddOpposite` 39, `Multiplicative` 50,
  `Additive` 35, `OrderDual` 25, `Lex` 19, `ULift` 22: an element is said by its value in the underlying type (`op x`).
  Many such rows are Lean plumbing (instances transported along the synonym): skip those with a one-line reason.
- family (a basis is a family of vectors with a property): `Module.Basis` 135, `OrthonormalBasis` 23: `b : ι → M` with
  `∃ B : Basis ι R M, ⇑B = b` (unique: `Basis.ext'`… check), values with `Classical.choose`.
- partial bijection: `PartialEquiv` 39, `OpenPartialHomeomorph` 62: NOT determined by the map alone (source, target and
  inverse are data): say it by the map with its source and target (`∃ e, ⇑e = f ∧ e.source = s ∧ e.target = t`, and
  check uniqueness before relying on it; where it is not unique, say the existence only and report it as such).

## The work
1. For each kind, establish the device with a dozen rows, then add the kind to scripts/mathlib_gap.py (DEVICES, with a
   comment saying how it is said), regenerate the ledger in your copy (`python3 scripts/mathlib_gap.py --reuse` after
   regenerating Check.lean and leanify.jsonl as the gate does) and report the open/blocked counts.
2. Mass-produce, most-used first, test articles GapNewDev<letter>N (20 claims or fewer), certified claims; stay in the
   vocabulary (TypesModel wrappers, Types entries) so that gates stay incremental.
3. Checkpoints in /tmp/agent-<letter>/ckpt-N/ after each kind that works.
