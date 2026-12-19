import GapUnblockJB2218.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2218.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2218 "article.tex" using GapUnblockJB2218.Proofs
