import GapDualEquivalenceAdjunctionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDualEquivalenceAdjunctionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDualEquivalenceAdjunctionValues "article.tex" using GapDualEquivalenceAdjunctionValues.Proofs
