import GapCostructuredProductMorphismRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCostructuredProductMorphismRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCostructuredProductMorphismRecovery "article.tex" using GapCostructuredProductMorphismRecovery.Proofs
