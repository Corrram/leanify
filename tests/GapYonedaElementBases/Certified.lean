import GapYonedaElementBases.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapYonedaElementBases.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapYonedaElementBases "article.tex" using GapYonedaElementBases.Proofs
