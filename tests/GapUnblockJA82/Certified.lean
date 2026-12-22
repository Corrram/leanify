import GapUnblockJA82.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA82.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA82 "article.tex" using GapUnblockJA82.Proofs
