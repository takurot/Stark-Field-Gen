import CustomField

def main (args : List String) : IO UInt32 :=
  StarkFieldGen.Manifest.run args
    (some (StarkFieldGen.CustomField.certs, StarkFieldGen.CustomField.constants))
