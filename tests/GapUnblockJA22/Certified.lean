import GapUnblockJA22.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA22.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA22 "article.tex" using GapUnblockJA22.Proofs
