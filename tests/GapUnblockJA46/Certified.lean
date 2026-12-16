import GapUnblockJA46.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA46.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA46 "article.tex" using GapUnblockJA46.Proofs
