import GapUnblockJA38.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA38.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA38 "article.tex" using GapUnblockJA38.Proofs
