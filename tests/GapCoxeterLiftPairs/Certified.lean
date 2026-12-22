import GapCoxeterLiftPairs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoxeterLiftPairs.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoxeterLiftPairs "article.tex" using GapCoxeterLiftPairs.Proofs
