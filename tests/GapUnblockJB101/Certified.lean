import GapUnblockJB101.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB101.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB101 "article.tex" using GapUnblockJB101.Proofs
