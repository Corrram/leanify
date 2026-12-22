import GapUnblockJB277.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB277.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB277 "article.tex" using GapUnblockJB277.Proofs
