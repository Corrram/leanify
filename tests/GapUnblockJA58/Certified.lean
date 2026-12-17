import GapUnblockJA58.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA58.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA58 "article.tex" using GapUnblockJA58.Proofs
