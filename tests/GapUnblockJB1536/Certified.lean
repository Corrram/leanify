import GapUnblockJB1536.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1536.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1536 "article.tex" using GapUnblockJB1536.Proofs
