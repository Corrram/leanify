import GapUnblockJA66.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA66.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA66 "article.tex" using GapUnblockJA66.Proofs
