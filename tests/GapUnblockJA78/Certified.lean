import GapUnblockJA78.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA78.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA78 "article.tex" using GapUnblockJA78.Proofs
