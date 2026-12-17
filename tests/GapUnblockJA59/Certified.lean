import GapUnblockJA59.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA59.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA59 "article.tex" using GapUnblockJA59.Proofs
