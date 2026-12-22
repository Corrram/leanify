import GapLaxTensorNaturality.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLaxTensorNaturality.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLaxTensorNaturality "article.tex" using GapLaxTensorNaturality.Proofs
