import GapUnblockJB172.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB172.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB172 "article.tex" using GapUnblockJB172.Proofs
