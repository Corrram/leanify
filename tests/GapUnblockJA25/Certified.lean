import GapUnblockJA25.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA25.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA25 "article.tex" using GapUnblockJA25.Proofs
