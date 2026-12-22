import GapUnblockJB107.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB107.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB107 "article.tex" using GapUnblockJB107.Proofs
