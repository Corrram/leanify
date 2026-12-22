import GapRegularFrobeniusFactorisations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRegularFrobeniusFactorisations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRegularFrobeniusFactorisations "article.tex" using GapRegularFrobeniusFactorisations.Proofs
