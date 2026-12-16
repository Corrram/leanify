import GapUnblockJA17.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA17.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA17 "article.tex" using GapUnblockJA17.Proofs
