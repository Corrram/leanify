import GapUnblockJA1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA1 "article.tex" using GapUnblockJA1.Proofs
