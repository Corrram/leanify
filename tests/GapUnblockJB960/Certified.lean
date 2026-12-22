import GapUnblockJB960.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB960.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB960 "article.tex" using GapUnblockJB960.Proofs
