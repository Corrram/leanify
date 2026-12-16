import GapUnblockJA28.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA28.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA28 "article.tex" using GapUnblockJA28.Proofs
