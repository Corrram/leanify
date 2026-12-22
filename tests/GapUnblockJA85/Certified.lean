import GapUnblockJA85.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA85.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA85 "article.tex" using GapUnblockJA85.Proofs
