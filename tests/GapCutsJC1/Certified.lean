import GapCutsJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCutsJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCutsJC1 "article.tex" using GapCutsJC1.Proofs
