import GapUnblockJA71.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA71.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA71 "article.tex" using GapUnblockJA71.Proofs
