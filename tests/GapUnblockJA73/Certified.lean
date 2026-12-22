import GapUnblockJA73.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA73.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA73 "article.tex" using GapUnblockJA73.Proofs
