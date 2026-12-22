import GapUnblockJA68.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA68.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA68 "article.tex" using GapUnblockJA68.Proofs
