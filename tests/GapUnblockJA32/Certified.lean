import GapUnblockJA32.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA32.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA32 "article.tex" using GapUnblockJA32.Proofs
