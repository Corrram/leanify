import GapUnblockJA64.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA64.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA64 "article.tex" using GapUnblockJA64.Proofs
