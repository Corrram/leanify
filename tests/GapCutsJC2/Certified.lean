import GapCutsJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCutsJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCutsJC2 "article.tex" using GapCutsJC2.Proofs
