import GapPreadditiveYonedaComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPreadditiveYonedaComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPreadditiveYonedaComponents "article.tex" using GapPreadditiveYonedaComponents.Proofs
