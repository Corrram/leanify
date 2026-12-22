import GapUnblockJA67.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA67.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA67 "article.tex" using GapUnblockJA67.Proofs
