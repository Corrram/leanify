import GapDirectImageStrongFactorisations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDirectImageStrongFactorisations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDirectImageStrongFactorisations "article.tex" using GapDirectImageStrongFactorisations.Proofs
