import GapUnblockJB433.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB433.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB433 "article.tex" using GapUnblockJB433.Proofs
