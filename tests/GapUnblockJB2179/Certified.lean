import GapUnblockJB2179.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2179.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2179 "article.tex" using GapUnblockJB2179.Proofs
