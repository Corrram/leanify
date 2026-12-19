import GapAdicCharacterCoordinates.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdicCharacterCoordinates.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdicCharacterCoordinates "article.tex" using GapAdicCharacterCoordinates.Proofs
