import GapUnblockJA12.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA12.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA12 "article.tex" using GapUnblockJA12.Proofs
