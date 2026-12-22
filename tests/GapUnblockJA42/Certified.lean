import GapUnblockJA42.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA42.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA42 "article.tex" using GapUnblockJA42.Proofs
