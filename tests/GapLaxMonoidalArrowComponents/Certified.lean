import GapLaxMonoidalArrowComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLaxMonoidalArrowComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLaxMonoidalArrowComponents "article.tex" using GapLaxMonoidalArrowComponents.Proofs
