import GapUnblockJA23.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA23.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA23 "article.tex" using GapUnblockJA23.Proofs
