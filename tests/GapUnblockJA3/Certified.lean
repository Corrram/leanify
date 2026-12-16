import GapUnblockJA3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA3 "article.tex" using GapUnblockJA3.Proofs
