import GapFullyFaithfulSheafCompositionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFullyFaithfulSheafCompositionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFullyFaithfulSheafCompositionValues "article.tex" using GapFullyFaithfulSheafCompositionValues.Proofs
