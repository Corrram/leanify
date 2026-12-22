import GapUnblockJA37.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA37.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA37 "article.tex" using GapUnblockJA37.Proofs
