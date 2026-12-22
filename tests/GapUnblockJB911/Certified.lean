import GapUnblockJB911.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB911.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB911 "article.tex" using GapUnblockJB911.Proofs
