import GapUnblockJB127.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB127.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB127 "article.tex" using GapUnblockJB127.Proofs
