import GapUnblockJB64.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB64.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB64 "article.tex" using GapUnblockJB64.Proofs
