import GapUnblockJA63.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA63.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA63 "article.tex" using GapUnblockJA63.Proofs
