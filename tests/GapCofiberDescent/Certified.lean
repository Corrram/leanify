import GapCofiberDescent.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCofiberDescent.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCofiberDescent "article.tex" using GapCofiberDescent.Proofs
