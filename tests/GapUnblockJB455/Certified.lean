import GapUnblockJB455.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB455.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB455 "article.tex" using GapUnblockJB455.Proofs
