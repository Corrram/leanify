import GapUnblockJA34.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA34.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA34 "article.tex" using GapUnblockJA34.Proofs
