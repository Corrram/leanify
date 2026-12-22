import GapGrothendieckColimitFibers.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGrothendieckColimitFibers.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGrothendieckColimitFibers "article.tex" using GapGrothendieckColimitFibers.Proofs
