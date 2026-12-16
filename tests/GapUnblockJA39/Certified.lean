import GapUnblockJA39.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA39.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA39 "article.tex" using GapUnblockJA39.Proofs
