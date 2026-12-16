import GapUnblockJA8.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA8.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA8 "article.tex" using GapUnblockJA8.Proofs
